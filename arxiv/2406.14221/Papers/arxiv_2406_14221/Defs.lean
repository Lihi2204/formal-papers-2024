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

public import PaperLib.FieldTheory.IntermediateField.RadicalTower
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Core Definitions for Solvable and Unsolvable Prime-Degree Equations

This module defines the fundamental algebraic and complex-conjugation notions used in Juliusz
Brzeziński and Jan Stevens, *On unsolvable equations of prime degree* (`arXiv:2406.14221`), stated
directly on canonical `Mathlib` and `PaperLib` carriers (`Subfield ℂ`, `IntermediateField`,
`Polynomial`, `IntermediateField.IsRadicalStep`, `IntermediateField.IsRadicalTowerChain`,
`IntermediateField.IsRadicalTower`, and `solvableByRad`).

## Main declarations

- `IsConjInvariant`: predicate asserting that a subfield `K : Subfield ℂ` is stable under complex
  conjugation (`∀ z ∈ K, star z ∈ K`), together with `conjRingEquiv` and closure criteria for
  simple extensions, conjugate-pair adjunctions, and roots of unity.
- `HasRealCoeffs`: predicate asserting that a polynomial `f : K[X]` over `K : Subfield ℂ` has
  real coefficients (`∀ n, ((f.coeff n : K) : ℂ).im = 0`), with equivalences to conjugation
  invariance and lifting to `ℝ[X]`.
- `complexRoots`, `realRoots`: finite sets of complex and real roots of `f : K[X]` in `ℂ`.
- `IsPrimeRadicalStep`, `IsPrimeRadicalTowerChain`, `IsConjInvariantPrimeRadicalChain`:
  prime-degree radical steps and conjugation-invariant radical chains.
- `IsPolySolvableByRadicals`, `IsIrreducibleRadical`, `IsReducibleRadical`,
  `IsPolySolvableByIrreducibleRadicals`, `isPolySolvableByRadicals_map_ringEquiv`: solvability
  by radicals, irreducible vs. reducible radicals, ring-equivalence transfer, and bridges to
  `solvableByRad` and `IntermediateField.IsRadicalTower`.
- `radNorm`: the nonnegative real `q`-th root `(Complex.normSq (a : ℂ)) ^ (1 / (q : ℝ))` of `a ā`.

## Source correspondence

- `Kronecker-Weber-final.tex` (`arXiv:2406.14221`):
  - Section 2.2 (`lines 510–538`): `IsPrimeRadicalStep`, `IsPrimeRadicalTowerChain`,
    `IsPolySolvableByRadicals`, `IsIrreducibleRadical`, `IsReducibleRadical`,
    `IsPolySolvableByIrreducibleRadicals`.
  - Section 2.3 (`line 645`): `IsConjInvariant`, `conjRingEquiv`,
    `isConjInvariant_adjoin_singleton_iff`.
  - Section 2.3 (`line 690`, `\label{lemRho}`): `radNorm`.
  - Section 3 (`line 726`, `\label{thmOurKronecker}`): `HasRealCoeffs`, `complexRoots`,
    `realRoots`, `IsConjInvariantPrimeRadicalChain`.
-/

public section

open Polynomial IntermediateField
open scoped ComplexConjugate

namespace Papers.arxiv_2406_14221

/-! ### Conjugation-invariant subfields of `ℂ` -/

/-- A subfield `K : Subfield ℂ` is *conjugation invariant* if complex conjugation maps `K` into
itself (hence restricts to a ring automorphism of `K`). -/
def IsConjInvariant (K : Subfield ℂ) : Prop :=
  ∀ z ∈ K, star z ∈ K

/-- Propositional unfolding equation for `IsConjInvariant`. -/
lemma isConjInvariant_def (K : Subfield ℂ) :
    IsConjInvariant K = ∀ z ∈ K, star z ∈ K := by rfl

/-- Unfolding equivalence for `IsConjInvariant`. -/
@[simp, grind =]
lemma isConjInvariant_iff {K : Subfield ℂ} :
    IsConjInvariant K ↔ ∀ z ∈ K, star z ∈ K := by rfl

/-- Complex conjugation restricted to a conjugation-invariant subfield `K : Subfield ℂ` as a ring
automorphism of `K`. -/
def conjRingEquiv {K : Subfield ℂ} (hK : IsConjInvariant K) : K ≃+* K where
  toFun z := ⟨star (z : ℂ), hK z z.2⟩
  invFun z := ⟨star (z : ℂ), hK z z.2⟩
  left_inv z := Subtype.ext (star_star (z : ℂ))
  right_inv z := Subtype.ext (star_star (z : ℂ))
  map_mul' z w := Subtype.ext ((star_mul (z : ℂ) (w : ℂ)).trans (mul_comm _ _))
  map_add' z w := Subtype.ext (star_add (z : ℂ) (w : ℂ))

@[simp]
lemma coe_conjRingEquiv_apply {K : Subfield ℂ} (hK : IsConjInvariant K) (z : K) :
    (conjRingEquiv hK z : ℂ) = star (z : ℂ) := by rfl

@[simp]
lemma conjRingEquiv_symm {K : Subfield ℂ} (hK : IsConjInvariant K) :
    (conjRingEquiv hK).symm = conjRingEquiv hK := by rfl

/-- Every subfield of `ℂ` contained in `ℝ` (all elements have zero imaginary part) is
conjugation invariant. -/
theorem isConjInvariant_of_forall_im_eq_zero {K : Subfield ℂ} (hK : ∀ z ∈ K, z.im = 0) :
    IsConjInvariant K := by
  intro z hz
  have hstar : star z = z := Complex.conj_eq_iff_im.mpr (hK z hz)
  rwa [hstar]

/-- The prime subfield `⊥ : Subfield ℂ` (isomorphic to `ℚ`) is conjugation invariant. -/
theorem isConjInvariant_bot : IsConjInvariant (⊥ : Subfield ℂ) := by
  apply isConjInvariant_of_forall_im_eq_zero
  intro z hz
  have hle : (⊥ : Subfield ℂ) ≤ Complex.ofRealHom.fieldRange := bot_le
  obtain ⟨r, rfl⟩ := hle hz
  exact Complex.ofReal_im r

/-- A simple extension `K(α)` of a conjugation-invariant subfield `K : Subfield ℂ` is conjugation
invariant if and only if `star α ∈ K(α)`. -/
theorem isConjInvariant_adjoin_singleton_iff {K : Subfield ℂ} (hK : IsConjInvariant K) (α : ℂ) :
    IsConjInvariant (IntermediateField.adjoin K {α}).toSubfield ↔
      star α ∈ IntermediateField.adjoin K {α} := by
  constructor
  · intro h
    exact h α (IntermediateField.mem_adjoin_simple_self K α)
  · intro hstar
    let L := IntermediateField.adjoin K ({α} : Set ℂ)
    let S : IntermediateField K ℂ :=
      { carrier := {z : ℂ | z ∈ L ∧ star z ∈ L}
        mul_mem' := fun {a b} ha hb ↦ ⟨L.mul_mem ha.1 hb.1, by
          rw [star_mul, mul_comm]; exact L.mul_mem ha.2 hb.2⟩
        add_mem' := fun {a b} ha hb ↦ ⟨L.add_mem ha.1 hb.1, by
          rw [star_add]; exact L.add_mem ha.2 hb.2⟩
        inv_mem' := fun {a} ha ↦ ⟨L.inv_mem ha.1, by
          rw [star_inv₀]; exact L.inv_mem ha.2⟩
        algebraMap_mem' := fun r ↦ ⟨IntermediateField.algebraMap_mem L r,
          IntermediateField.algebraMap_mem L ⟨star (r : ℂ), hK r r.2⟩⟩ }
    have hL_le : L ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨IntermediateField.mem_adjoin_simple_self K z, hstar⟩
    intro z hz
    exact (hL_le hz).2

/-- Adjoining both `α` and `star α` to a conjugation-invariant subfield `K : Subfield ℂ` yields a
conjugation-invariant subfield. -/
theorem isConjInvariant_adjoin_pair {K : Subfield ℂ} (hK : IsConjInvariant K) (α : ℂ) :
    IsConjInvariant (IntermediateField.adjoin K ({α, star α} : Set ℂ)).toSubfield := by
  let L := IntermediateField.adjoin K ({α, star α} : Set ℂ)
  let S : IntermediateField K ℂ :=
    { carrier := {z : ℂ | z ∈ L ∧ star z ∈ L}
      mul_mem' := fun {a b} ha hb ↦ ⟨L.mul_mem ha.1 hb.1, by
        rw [star_mul, mul_comm]; exact L.mul_mem ha.2 hb.2⟩
      add_mem' := fun {a b} ha hb ↦ ⟨L.add_mem ha.1 hb.1, by
        rw [star_add]; exact L.add_mem ha.2 hb.2⟩
      inv_mem' := fun {a} ha ↦ ⟨L.inv_mem ha.1, by
        rw [star_inv₀]; exact L.inv_mem ha.2⟩
      algebraMap_mem' := fun r ↦ ⟨IntermediateField.algebraMap_mem L r,
        IntermediateField.algebraMap_mem L ⟨star (r : ℂ), hK r r.2⟩⟩ }
  have hL_le : L ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨IntermediateField.subset_adjoin K _ (by simp),
             IntermediateField.subset_adjoin K _ (by simp)⟩
    · exact ⟨IntermediateField.subset_adjoin K _ (by simp),
             by rw [star_star]; exact IntermediateField.subset_adjoin K _ (by simp)⟩
  intro z hz
  exact (hL_le hz).2

/-- Adjoining a root of unity `ζ` (`ζ ^ n = 1` with `n ≠ 0`) to a conjugation-invariant subfield
`K : Subfield ℂ` yields a conjugation-invariant subfield. -/
theorem isConjInvariant_adjoin_rootOfUnity {K : Subfield ℂ} (hK : IsConjInvariant K)
    {n : ℕ} (hn : n ≠ 0) {ζ : ℂ} (hζ : ζ ^ n = 1) :
    IsConjInvariant (IntermediateField.adjoin K {ζ}).toSubfield := by
  rw [isConjInvariant_adjoin_singleton_iff hK]
  have hnorm : Complex.normSq ζ = 1 := by
    have h1 : Complex.normSq (ζ ^ n) = 1 := by rw [hζ, map_one]
    rw [map_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg ζ) hn).mp h1
  have hmul : ζ * star ζ = 1 := by
    change ζ * (starRingEnd ℂ) ζ = 1
    rw [Complex.mul_conj, hnorm, Complex.ofReal_one]
  have hζ_ne : ζ ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hstar_eq : star ζ = ζ⁻¹ := mul_left_cancel₀ hζ_ne (by rw [hmul, mul_inv_cancel₀ hζ_ne])
  rw [hstar_eq]
  exact (IntermediateField.adjoin K {ζ}).inv_mem (IntermediateField.mem_adjoin_simple_self K ζ)

/-! ### Polynomials with real coefficients and root sets in `ℂ` -/

/-- A polynomial `f : K[X]` over `K : Subfield ℂ` has *real coefficients* if every coefficient has
zero imaginary part in `ℂ`. -/
def HasRealCoeffs {K : Subfield ℂ} (f : K[X]) : Prop :=
  ∀ n : ℕ, ((f.coeff n : K) : ℂ).im = 0

/-- Propositional unfolding equation for `HasRealCoeffs`. -/
lemma hasRealCoeffs_def {K : Subfield ℂ} (f : K[X]) :
    HasRealCoeffs f = ∀ n : ℕ, ((f.coeff n : K) : ℂ).im = 0 := by rfl

/-- Unfolding equivalence for `HasRealCoeffs`. -/
@[simp, grind =]
lemma hasRealCoeffs_iff {K : Subfield ℂ} {f : K[X]} :
    HasRealCoeffs f ↔ ∀ n : ℕ, ((f.coeff n : K) : ℂ).im = 0 := by rfl

/-- Every polynomial over a subfield of `ℂ` contained in `ℝ` has real coefficients. -/
theorem hasRealCoeffs_of_forall_im_eq_zero {K : Subfield ℂ} (hK : ∀ z ∈ K, z.im = 0) (f : K[X]) :
    HasRealCoeffs f :=
  fun n ↦ hK (f.coeff n : K) (f.coeff n).2

/-- `f : K[X]` has real coefficients if and only if its image in `ℂ[X]` is fixed by coefficientwise
complex conjugation. -/
theorem hasRealCoeffs_iff_map_starRingEnd {K : Subfield ℂ} (f : K[X]) :
    HasRealCoeffs f ↔
      (f.map (Subfield.subtype K)).map (starRingEnd ℂ) = f.map (Subfield.subtype K) := by
  constructor
  · intro hf
    ext n
    simp only [coeff_map, Subfield.coe_subtype, starRingEnd_apply]
    exact Complex.conj_eq_iff_im.mpr (hf n)
  · intro h n
    have hn := congr_arg (fun p : ℂ[X] ↦ p.coeff n) h
    simp only [coeff_map, Subfield.coe_subtype, starRingEnd_apply] at hn
    exact Complex.conj_eq_iff_im.mp hn

/-- `f : K[X]` has real coefficients if and only if its image in `ℂ[X]` equals
`g.map (algebraMap ℝ ℂ)` for some polynomial `g : ℝ[X]` of the same degree. -/
theorem hasRealCoeffs_iff_exists_real_poly {K : Subfield ℂ} (f : K[X]) :
    HasRealCoeffs f ↔
      ∃ g : ℝ[X], g.natDegree = f.natDegree ∧
        f.map (Subfield.subtype K) = g.map (algebraMap ℝ ℂ) := by
  constructor
  · intro hf
    let g : ℝ[X] := ∑ i ∈ f.support, Polynomial.monomial i ((f.coeff i : K) : ℂ).re
    have hg_coeff : ∀ n : ℕ, g.coeff n = ((f.coeff n : K) : ℂ).re := by
      intro n
      change (Polynomial.lcoeff ℝ n) (∑ i ∈ f.support,
        Polynomial.monomial i ((f.coeff i : K) : ℂ).re) = _
      rw [map_sum]
      simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        mem_support_iff]
      split_ifs with h
      · rfl
      · push Not at h
        simp [h]
    have hmap : g.map (algebraMap ℝ ℂ) = f.map (Subfield.subtype K) := by
      ext n
      rw [coeff_map, hg_coeff, coeff_map, Subfield.coe_subtype]
      exact Complex.ext rfl (by simp [hf n])
    refine ⟨g, ?_, hmap.symm⟩
    rw [← natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hmap,
      natDegree_map_eq_of_injective (Subfield.subtype K).injective]
  · rintro ⟨g, -, hg⟩ n
    have hcoeff := congr_arg (fun p : ℂ[X] ↦ p.coeff n) hg
    simp only [coeff_map, Subfield.coe_subtype] at hcoeff
    rw [hcoeff]
    exact Complex.ofReal_im _

/-- The finite set of complex roots of a polynomial `f : K[X]` over `K : Subfield ℂ`. -/
noncomputable def complexRoots {K : Subfield ℂ} (f : K[X]) : Finset ℂ :=
  (f.map (Subfield.subtype K)).roots.toFinset

/-- Propositional unfolding equation for `complexRoots`. -/
lemma complexRoots_def {K : Subfield ℂ} (f : K[X]) :
    complexRoots f = (f.map (Subfield.subtype K)).roots.toFinset := by rfl

/-- The finite set of real roots (`z.im = 0`) of a polynomial `f : K[X]` over `K : Subfield ℂ`. -/
noncomputable def realRoots {K : Subfield ℂ} (f : K[X]) : Finset ℂ :=
  (complexRoots f).filter fun z ↦ z.im = 0

/-- Propositional unfolding equation for `realRoots`. -/
lemma realRoots_def {K : Subfield ℂ} (f : K[X]) :
    realRoots f = (complexRoots f).filter fun z ↦ z.im = 0 := by rfl

lemma mem_complexRoots_iff {K : Subfield ℂ} {f : K[X]} (hf : f ≠ 0) {z : ℂ} :
    z ∈ complexRoots f ↔ aeval z f = 0 := by
  have hf' : f.map (Subfield.subtype K) ≠ 0 := Polynomial.map_ne_zero hf
  rw [complexRoots, Multiset.mem_toFinset, mem_roots hf', IsRoot.def, aeval_def,
    eval₂_eq_eval_map]
  rfl

lemma mem_realRoots_iff {K : Subfield ℂ} {f : K[X]} (hf : f ≠ 0) {z : ℂ} :
    z ∈ realRoots f ↔ aeval z f = 0 ∧ z.im = 0 := by
  simp [realRoots, mem_complexRoots_iff hf]

lemma realRoots_subset_complexRoots {K : Subfield ℂ} (f : K[X]) :
    realRoots f ⊆ complexRoots f :=
  Finset.filter_subset _ _

lemma realRoots_card_le_complexRoots_card {K : Subfield ℂ} (f : K[X]) :
    (realRoots f).card ≤ (complexRoots f).card :=
  Finset.card_le_card (realRoots_subset_complexRoots f)

/-- For a nonzero polynomial `f : K[X]` over `K : Subfield ℂ`, all complex roots are real if and
only if `(realRoots f).card = (complexRoots f).card`. -/
theorem realRoots_card_eq_iff_forall_im_eq_zero {K : Subfield ℂ} {f : K[X]} (hf : f ≠ 0) :
    (realRoots f).card = (complexRoots f).card ↔ ∀ z : ℂ, aeval z f = 0 → z.im = 0 := by
  rw [realRoots]
  constructor
  · intro h z hz
    have hmem : z ∈ complexRoots f := (mem_complexRoots_iff hf).mpr hz
    have heq : (complexRoots f).filter (fun w ↦ w.im = 0) = complexRoots f :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq h.symm)
    rw [← heq, Finset.mem_filter] at hmem
    exact hmem.2
  · intro h
    have heq : (complexRoots f).filter (fun w ↦ w.im = 0) = complexRoots f := by
      rw [Finset.filter_eq_self]
      intro z hz
      exact h z ((mem_complexRoots_iff hf).mp hz)
    rw [heq]

/-! ### Prime-degree radical steps, radical solvability, and irreducible vs. reducible radicals -/

/-- A simple radical step `K ⊆ L` of prime degree `q`: `q` is prime, `α ^ q ∈ K`, and
`L = K ⊔ F⟮α⟯`. -/
def IsPrimeRadicalStep {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K L : IntermediateField F E) (α : E) (q : ℕ) : Prop :=
  q.Prime ∧ IntermediateField.IsRadicalStep K L α q

/-- Propositional unfolding equation for `IsPrimeRadicalStep`. -/
lemma isPrimeRadicalStep_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K L : IntermediateField F E) (α : E) (q : ℕ) :
    IsPrimeRadicalStep K L α q = (q.Prime ∧ IntermediateField.IsRadicalStep K L α q) := by rfl

/-- Unfolding equivalence for `IsPrimeRadicalStep`. -/
@[simp, grind =]
lemma isPrimeRadicalStep_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {K L : IntermediateField F E} {α : E} {q : ℕ} :
    IsPrimeRadicalStep K L α q ↔ q.Prime ∧ IntermediateField.IsRadicalStep K L α q := by rfl

/-- A finite chain `K = M 0 ≤ M 1 ≤ ... ≤ M t = L` of prime-degree simple radical steps. -/
def IsPrimeRadicalTowerChain {F E : Type*} [Field F] [Field E] [Algebra F E] {t : ℕ}
    (K L : IntermediateField F E) (M : Fin (t + 1) → IntermediateField F E) : Prop :=
  M 0 = K ∧ M (Fin.last t) = L ∧
    ∀ i : Fin t, ∃ (α : E) (q : ℕ), IsPrimeRadicalStep (M i.castSucc) (M i.succ) α q

/-- Unfolding equivalence for `IsPrimeRadicalTowerChain`. -/
@[simp, grind =]
lemma isPrimeRadicalTowerChain_iff {F E : Type*} [Field F] [Field E] [Algebra F E] {t : ℕ}
    {K L : IntermediateField F E} {M : Fin (t + 1) → IntermediateField F E} :
    IsPrimeRadicalTowerChain K L M ↔ M 0 = K ∧ M (Fin.last t) = L ∧
      ∀ i : Fin t, ∃ (α : E) (q : ℕ), IsPrimeRadicalStep (M i.castSucc) (M i.succ) α q := by
  rfl

/-- Every prime-degree radical tower chain is a radical tower chain in the sense of
`IntermediateField.IsRadicalTowerChain`. -/
theorem IsPrimeRadicalTowerChain.toIsRadicalTowerChain {F E : Type*} [Field F] [Field E]
    [Algebra F E] {t : ℕ} {K L : IntermediateField F E}
    {M : Fin (t + 1) → IntermediateField F E} (h : IsPrimeRadicalTowerChain K L M) :
    IntermediateField.IsRadicalTowerChain K L M :=
  ⟨h.1, h.2.1, fun i ↦ let ⟨α, q, hq⟩ := h.2.2 i; ⟨α, q, hq.2⟩⟩

/-- A finite chain `K = M 0 ≤ M 1 ≤ ... ≤ M t = L` of conjugation-invariant subfields of `ℂ`
where each step `M (i + 1) = (M i)(α_i)` adjoins a root `α_i` of a prime-degree binomial
`X ^ q_i - a_i` with `a_i ∈ M i`. -/
def IsConjInvariantPrimeRadicalChain {t : ℕ} (K L : Subfield ℂ)
    (M : Fin (t + 1) → Subfield ℂ) : Prop :=
  M 0 = K ∧ M (Fin.last t) = L ∧
    (∀ j : Fin (t + 1), IsConjInvariant (M j)) ∧
    ∀ i : Fin t, ∃ (α : ℂ) (q : ℕ),
      q.Prime ∧ α ^ q ∈ M i.castSucc ∧
      M i.succ = (IntermediateField.adjoin (M i.castSucc) ({α} : Set ℂ)).toSubfield

/-- Unfolding equivalence for `IsConjInvariantPrimeRadicalChain`. -/
@[simp, grind =]
lemma isConjInvariantPrimeRadicalChain_iff {t : ℕ} {K L : Subfield ℂ}
    {M : Fin (t + 1) → Subfield ℂ} :
    IsConjInvariantPrimeRadicalChain K L M ↔
      M 0 = K ∧ M (Fin.last t) = L ∧
        (∀ j : Fin (t + 1), IsConjInvariant (M j)) ∧
        ∀ i : Fin t, ∃ (α : ℂ) (q : ℕ),
          q.Prime ∧ α ^ q ∈ M i.castSucc ∧
          M i.succ = (IntermediateField.adjoin (M i.castSucc) ({α} : Set ℂ)).toSubfield := by
  rfl

/-- A polynomial `f : F[X]` is *solvable by radicals* over `F` if every root of `f` in
`f.rootSet (AlgebraicClosure F)` belongs to `solvableByRad F (AlgebraicClosure F)` — equivalently,
the splitting field of `f` inside `AlgebraicClosure F` is contained in a radical tower over `F`. -/
def IsPolySolvableByRadicals {F : Type*} [Field F] (f : F[X]) : Prop :=
  IntermediateField.adjoin F (f.rootSet (AlgebraicClosure F)) ≤ solvableByRad F (AlgebraicClosure F)

/-- Propositional unfolding equation for `IsPolySolvableByRadicals`. -/
lemma isPolySolvableByRadicals_def {F : Type*} [Field F] (f : F[X]) :
    IsPolySolvableByRadicals f =
      (IntermediateField.adjoin F (f.rootSet (AlgebraicClosure F)) ≤
        solvableByRad F (AlgebraicClosure F)) := by rfl

/-- Unfolding equivalence for `IsPolySolvableByRadicals`. -/
@[simp, grind =]
lemma isPolySolvableByRadicals_iff {F : Type*} [Field F] {f : F[X]} :
    IsPolySolvableByRadicals f ↔
      ∀ α : AlgebraicClosure F, α ∈ f.rootSet (AlgebraicClosure F) →
        α ∈ solvableByRad F (AlgebraicClosure F) := by
  rw [IsPolySolvableByRadicals, IntermediateField.adjoin_le_iff]
  rfl

/-- Equivalence between `IsPolySolvableByRadicals f` and radical solvability of the splitting field
of `f` inside `AlgebraicClosure F`. -/
theorem isPolySolvableByRadicals_iff_isRadicallySolvable {F : Type*} [Field F] (f : F[X]) :
    IsPolySolvableByRadicals f ↔
      IntermediateField.IsRadicallySolvable (⊥ : IntermediateField F (AlgebraicClosure F))
        (IntermediateField.adjoin F (f.rootSet (AlgebraicClosure F))) := by
  have : FiniteDimensional F (IntermediateField.adjoin F (f.rootSet (AlgebraicClosure F))) := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx ↦ ?_
    exact isAlgebraic_iff_isIntegral.mp ⟨f, (mem_rootSet.mp hx).1, (mem_rootSet.mp hx).2⟩
  exact (IntermediateField.isRadicallySolvable_bot_iff_le_solvableByRad).symm

/-- Helper: transporting `solvableByRad` along an `F`-algebra homomorphism. -/
private theorem map_mem_solvableByRad {F E E' : Type*} [Field F] [Field E] [Field E']
    [Algebra F E] [Algebra F E'] (φ : E →ₐ[F] E') {x : E} (hx : x ∈ solvableByRad F E) :
    φ x ∈ solvableByRad F E' := by
  have hle : solvableByRad F E ≤ (solvableByRad F E').comap φ := by
    refine solvableByRad_le fun y n hn hy ↦ ?_
    change φ (y ^ n) ∈ solvableByRad F E' at hy
    rw [map_pow] at hy
    exact solvableByRad.rad_mem hn hy
  exact hle hx

/-- Over a subfield `K : Subfield ℂ`, a nonzero polynomial `f : K[X]` is solvable by radicals if
and only if every complex root of `f` lies in `solvableByRad K ℂ`. -/
theorem isPolySolvableByRadicals_iff_forall_root_mem_solvableByRad {K : Subfield ℂ} {f : K[X]}
    (hf0 : f ≠ 0) :
    IsPolySolvableByRadicals f ↔ ∀ z : ℂ, aeval z f = 0 → z ∈ solvableByRad K ℂ := by
  let ι : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  have hroot_mem_range : ∀ {p : K[X]}, p ≠ 0 → ∀ x : ℂ, aeval x p = 0 → x ∈ ι.fieldRange := by
    intro p hp0 x hpx
    have hsplits : (p.map (algebraMap K (AlgebraicClosure K))).Splits := IsAlgClosed.splits _
    obtain ⟨s, hs⟩ := splits_iff_exists_multiset.mp hsplits
    have hpx' : eval x (p.map (algebraMap K ℂ)) = 0 := by
      rwa [aeval_def, eval₂_eq_eval_map] at hpx
    have hmap_p : p.map (algebraMap K ℂ) =
        (p.map (algebraMap K (AlgebraicClosure K))).map ι.toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact ι.comp_algebraMap.symm
    rw [hmap_p, hs, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      eval_mul, eval_C, eval_multiset_prod, mul_eq_zero, Multiset.prod_eq_zero_iff] at hpx'
    rcases hpx' with hlc | hmem'
    · exfalso
      have hlc' : (algebraMap K ℂ) p.leadingCoeff = 0 := by
        have hinj := (algebraMap K (AlgebraicClosure K)).injective
        simpa [Polynomial.leadingCoeff_map_of_injective hinj] using hlc
      exact hp0 (leadingCoeff_eq_zero.mp ((map_eq_zero_iff _ (algebraMap K ℂ).injective).mp hlc'))
    · rw [Multiset.mem_map] at hmem'
      obtain ⟨q, hq, hqx⟩ := hmem'
      rw [Multiset.mem_map] at hq
      obtain ⟨r, hr, rfl⟩ := hq
      rw [Multiset.mem_map] at hr
      obtain ⟨w, -, rfl⟩ := hr
      simp only [Polynomial.map_sub, map_X, Polynomial.map_C, eval_sub, eval_X,
        eval_C, sub_eq_zero] at hqx
      exact ⟨w, hqx.symm⟩
  constructor
  · intro h z hz
    obtain ⟨w, rfl⟩ := hroot_mem_range hf0 z hz
    have hw : aeval w f = 0 := by
      have : ι (aeval w f) = 0 := by
        rw [← Polynomial.aeval_algHom_apply]
        exact hz
      exact (map_eq_zero ι).mp this
    exact map_mem_solvableByRad ι (isPolySolvableByRadicals_iff.mp h w (mem_rootSet.mpr ⟨hf0, hw⟩))
  · intro h
    rw [isPolySolvableByRadicals_iff]
    intro α hα
    have hα0 : aeval α f = 0 := (mem_rootSet.mp hα).2
    have hι_root : aeval (ι α) f = 0 := by
      rw [Polynomial.aeval_algHom_apply, hα0, map_zero]
    have hmem : ι α ∈ solvableByRad K ℂ := h (ι α) hι_root
    have hrad : IntermediateField.IsRadicallySolvable (⊥ : IntermediateField K ℂ) K⟮ι α⟯ :=
      IntermediateField.isRadicallySolvable_adjoin_simple_of_mem_solvableByRad hmem
    obtain ⟨M, hle, hT⟩ := (IntermediateField.isRadicallySolvable_iff _ _).mp hrad
    have hM_le_range : M ≤ ι.fieldRange := by
      intro x hx
      have hx_alg : IsAlgebraic K x :=
        isAlgebraic_solvableByRad (F := K) (E := ℂ) x (hT.le_solvableByRad hx)
      obtain ⟨p, hp0, hpx⟩ := hx_alg
      exact hroot_mem_range hp0 x hpx
    have hα_in_M : ι α ∈ M := hle (IntermediateField.mem_adjoin_simple_self K (ι α))
    have hpull : ∀ {A B : IntermediateField K ℂ}, A ≤ ι.fieldRange → B ≤ ι.fieldRange →
        IntermediateField.IsRadicalTower A B →
        IntermediateField.IsRadicalTower (A.comap ι) (B.comap ι) := by
      intro A B hA hB hAB
      induction hAB with
      | refl => exact .refl
      | @step N x n hn hx _ ih =>
        have hN_le : N ≤ ι.fieldRange := le_trans le_sup_left hB
        have hx_in : x ∈ ι.fieldRange :=
          hB (le_sup_right (a := N) (b := K⟮x⟯) (IntermediateField.mem_adjoin_simple_self K x))
        obtain ⟨y, rfl⟩ := hx_in
        have hy_pow : y ^ n ∈ N.comap ι := by
          change ι (y ^ n) ∈ N
          rwa [map_pow]
        have hsup : (N ⊔ K⟮ι y⟯).comap ι = N.comap ι ⊔ K⟮y⟯ := by
          apply le_antisymm
          · intro z hz
            change ι z ∈ N ⊔ K⟮ι y⟯ at hz
            have heq : N ⊔ K⟮ι y⟯ = (N.comap ι ⊔ K⟮y⟯).map ι := by
              rw [IntermediateField.map_sup, IntermediateField.adjoin_map, Set.image_singleton]
              congr 1
              ext w
              simp only [IntermediateField.mem_map]
              constructor
              · intro hw
                obtain ⟨u, rfl⟩ := hN_le hw
                exact ⟨u, hw, rfl⟩
              · rintro ⟨u, hu, rfl⟩
                exact hu
            rw [heq] at hz
            obtain ⟨w, hw, hzw⟩ := hz
            exact (ι.injective hzw) ▸ hw
          · refine sup_le ?_ ?_
            · intro z hz
              exact le_sup_left (a := N) (b := K⟮ι y⟯) hz
            · rw [IntermediateField.adjoin_simple_le_iff]
              exact le_sup_right (a := N) (b := K⟮ι y⟯)
                (IntermediateField.mem_adjoin_simple_self K (ι y))
        change IntermediateField.IsRadicalTower (A.comap ι) ((N ⊔ K⟮ι y⟯).comap ι)
        rw [hsup]
        exact (ih hN_le).snoc hn hy_pow
    have hbot_comap : (⊥ : IntermediateField K ℂ).comap ι = ⊥ := by
      ext z
      change ι z ∈ (⊥ : IntermediateField K ℂ) ↔ z ∈ (⊥ : IntermediateField K (AlgebraicClosure K))
      simp only [IntermediateField.mem_bot]
      constructor
      · rintro ⟨c, hc⟩
        exact ⟨c, ι.injective (by change ι (algebraMap K _ c) = ι z; rw [AlgHom.commutes, hc])⟩
      · rintro ⟨c, rfl⟩
        exact ⟨c, (AlgHom.commutes ι c).symm⟩
    have hS_tower :
        IntermediateField.IsRadicalTower (⊥ : IntermediateField K (AlgebraicClosure K))
          (M.comap ι) := by
      rw [← hbot_comap]
      exact hpull bot_le hM_le_range hT
    exact hS_tower.le_solvableByRad hα_in_M

/-- An element `α : E` is an *irreducible radical* of degree `q` over `F` if `0 < q` and `α ^ q = a`
for some `a : F` such that `X ^ q - C a` is irreducible in `F[X]`. -/
def IsIrreducibleRadical (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (α : E) (q : ℕ) : Prop :=
  0 < q ∧ ∃ a : F, α ^ q = algebraMap F E a ∧ Irreducible (X ^ q - C a)

/-- Propositional unfolding equation for `IsIrreducibleRadical`. -/
lemma isIrreducibleRadical_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (α : E) (q : ℕ) :
    IsIrreducibleRadical F α q =
      (0 < q ∧ ∃ a : F, α ^ q = algebraMap F E a ∧ Irreducible (X ^ q - C a)) := by
  rfl

/-- Unfolding equivalence for `IsIrreducibleRadical`. -/
@[simp, grind =]
lemma isIrreducibleRadical_iff {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E]
    {α : E} {q : ℕ} :
    IsIrreducibleRadical F α q ↔
      0 < q ∧ ∃ a : F, α ^ q = algebraMap F E a ∧ Irreducible (X ^ q - C a) := by
  rfl

/-- An element `α : E` is a *reducible radical* of degree `q` over `F` if `0 < q` and `α ^ q = a`
for some `a : F` such that `X ^ q - C a` is not irreducible in `F[X]`. -/
def IsReducibleRadical (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (α : E) (q : ℕ) : Prop :=
  0 < q ∧ ∃ a : F, α ^ q = algebraMap F E a ∧ ¬ Irreducible (X ^ q - C a)

/-- Propositional unfolding equation for `IsReducibleRadical`. -/
lemma isReducibleRadical_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (α : E) (q : ℕ) :
    IsReducibleRadical F α q =
      (0 < q ∧ ∃ a : F, α ^ q = algebraMap F E a ∧ ¬ Irreducible (X ^ q - C a)) := by
  rfl

/-- Unfolding equivalence for `IsReducibleRadical`. -/
@[simp, grind =]
lemma isReducibleRadical_iff {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E]
    {α : E} {q : ℕ} :
    IsReducibleRadical F α q ↔
      0 < q ∧ ∃ a : F, α ^ q = algebraMap F E a ∧ ¬ Irreducible (X ^ q - C a) := by
  rfl

/-- A polynomial `f : F[X]` is *solvable by irreducible radicals* over `F` if a splitting field
of `f` inside `AlgebraicClosure F` is contained in a radical tower whose every step adjoins an
irreducible radical over the preceding intermediate field. -/
def IsPolySolvableByIrreducibleRadicals {F : Type*} [Field F] (f : F[X]) : Prop :=
  ∃ (t : ℕ) (M : Fin (t + 1) → IntermediateField F (AlgebraicClosure F)),
    M 0 = ⊥ ∧ IntermediateField.adjoin F (f.rootSet (AlgebraicClosure F)) ≤ M (Fin.last t) ∧
    ∀ i : Fin t, ∃ (α : AlgebraicClosure F) (q : ℕ),
      IntermediateField.IsRadicalStep (M i.castSucc) (M i.succ) α q ∧
      IsIrreducibleRadical (M i.castSucc) α q

/-- Propositional unfolding equation for `IsPolySolvableByIrreducibleRadicals`. -/
lemma isPolySolvableByIrreducibleRadicals_def {F : Type*} [Field F] (f : F[X]) :
    IsPolySolvableByIrreducibleRadicals f =
      (∃ (t : ℕ) (M : Fin (t + 1) → IntermediateField F (AlgebraicClosure F)),
        M 0 = ⊥ ∧ IntermediateField.adjoin F (f.rootSet (AlgebraicClosure F)) ≤ M (Fin.last t) ∧
        ∀ i : Fin t, ∃ (α : AlgebraicClosure F) (q : ℕ),
          IntermediateField.IsRadicalStep (M i.castSucc) (M i.succ) α q ∧
          IsIrreducibleRadical (M i.castSucc) α q) := by
  rfl

/-- Unfolding equivalence for `IsPolySolvableByIrreducibleRadicals`. -/
@[simp, grind =]
lemma isPolySolvableByIrreducibleRadicals_iff {F : Type*} [Field F] {f : F[X]} :
    IsPolySolvableByIrreducibleRadicals f ↔
      ∃ (t : ℕ) (M : Fin (t + 1) → IntermediateField F (AlgebraicClosure F)),
        M 0 = ⊥ ∧ IntermediateField.adjoin F (f.rootSet (AlgebraicClosure F)) ≤ M (Fin.last t) ∧
        ∀ i : Fin t, ∃ (α : AlgebraicClosure F) (q : ℕ),
          IntermediateField.IsRadicalStep (M i.castSucc) (M i.succ) α q ∧
          IsIrreducibleRadical (M i.castSucc) α q := by
  rfl

/-! ### The nonnegative real `q`-th root of `a * star a` -/

/-- For a prime `q` and `a : K` with `K : Subfield ℂ`, `radNorm q a` is the nonnegative real
`q`-th root `(Complex.normSq (a : ℂ)) ^ (1 / (q : ℝ))` of `a * star a`. -/
noncomputable def radNorm {K : Subfield ℂ} (q : ℕ) (a : K) : ℝ :=
  Real.rpow (Complex.normSq (a : ℂ)) (1 / (q : ℝ))

/-- Propositional unfolding equation for `radNorm`. -/
lemma radNorm_def {K : Subfield ℂ} (q : ℕ) (a : K) :
    radNorm q a = Real.rpow (Complex.normSq (a : ℂ)) (1 / (q : ℝ)) := by rfl

lemma radNorm_nonneg {K : Subfield ℂ} (q : ℕ) (a : K) : 0 ≤ radNorm q a :=
  Real.rpow_nonneg (Complex.normSq_nonneg _) _

lemma radNorm_zero {K : Subfield ℂ} {q : ℕ} (hq : q ≠ 0) : radNorm q (0 : K) = 0 := by
  simp only [radNorm, ZeroMemClass.coe_zero, map_zero, one_div]
  exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hq))

/-- Solvability by radicals is preserved under coefficientwise ring equivalence for nonzero
polynomials. -/
theorem isPolySolvableByRadicals_map_ringEquiv {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) {f : K[X]} (hf0 : f ≠ 0) (hsolv : IsPolySolvableByRadicals f) :
    IsPolySolvableByRadicals (f.map e.toRingHom) := by
  let _ : Algebra K (AlgebraicClosure L) :=
    RingHom.toAlgebra ((algebraMap L (AlgebraicClosure L)).comp e.toRingHom)
  let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let S : IntermediateField K (AlgebraicClosure K) :=
    { carrier := {x | ι x ∈ solvableByRad L (AlgebraicClosure L)}
      mul_mem' := fun {a b} ha hb ↦ by
        change ι (a * b) ∈ solvableByRad L (AlgebraicClosure L)
        rw [map_mul]; exact mul_mem ha hb
      add_mem' := fun {a b} ha hb ↦ by
        change ι (a + b) ∈ solvableByRad L (AlgebraicClosure L)
        rw [map_add]; exact add_mem ha hb
      inv_mem' := fun {a} ha ↦ by
        change ι a⁻¹ ∈ solvableByRad L (AlgebraicClosure L)
        rw [map_inv₀]; exact inv_mem ha
      algebraMap_mem' := fun c ↦ by
        change ι (algebraMap K (AlgebraicClosure K) c) ∈ solvableByRad L (AlgebraicClosure L)
        rw [AlgHom.commutes]
        exact IntermediateField.algebraMap_mem _ (e c) }
  have hS : solvableByRad K (AlgebraicClosure K) ≤ S := solvableByRad_le fun y n hn hy ↦ by
    change ι (y ^ n) ∈ solvableByRad L (AlgebraicClosure L) at hy
    rw [map_pow] at hy; exact solvableByRad.rad_mem hn hy
  rw [isPolySolvableByRadicals_iff]
  intro α' hα'
  have hα'_zero : aeval α' (f.map e.toRingHom) = 0 := (mem_rootSet.mp hα').2
  obtain ⟨s, hs⟩ := splits_iff_exists_multiset.mp (IsAlgClosed.splits
    (f.map (algebraMap K (AlgebraicClosure K))))
  have hmap_f : (f.map e.toRingHom).map (algebraMap L (AlgebraicClosure L)) =
      (f.map (algebraMap K (AlgebraicClosure K))).map ι.toRingHom := by
    rw [Polynomial.map_map, Polynomial.map_map]; congr 1; exact ι.comp_algebraMap.symm
  have heval : eval α' ((f.map e.toRingHom).map (algebraMap L (AlgebraicClosure L))) = 0 := by
    rwa [aeval_def, eval₂_eq_eval_map] at hα'_zero
  rw [hmap_f, hs, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    eval_mul, eval_C, eval_multiset_prod, mul_eq_zero, Multiset.prod_eq_zero_iff] at heval
  rcases heval with hlc | hmem
  · exfalso
    have h1 : ι ((algebraMap K (AlgebraicClosure K)) f.leadingCoeff) = 0 := by
      simpa [Polynomial.leadingCoeff_map_of_injective
        (algebraMap K (AlgebraicClosure K)).injective] using hlc
    exact hf0 (leadingCoeff_eq_zero.mp ((map_eq_zero_iff _
      (algebraMap K (AlgebraicClosure K)).injective).mp ((map_eq_zero ι).mp h1)))
  · rw [Multiset.mem_map] at hmem; obtain ⟨q, hq, hqα⟩ := hmem
    rw [Multiset.mem_map] at hq; obtain ⟨r, hr, rfl⟩ := hq
    rw [Multiset.mem_map] at hr; obtain ⟨w, -, rfl⟩ := hr
    simp only [Polynomial.map_sub, map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
      sub_eq_zero] at hqα
    change α' = ι w at hqα
    have hw_root : aeval w f = 0 := (map_eq_zero ι).mp (by
      rw [← Polynomial.aeval_algHom_apply ι w f, ← hqα]
      change eval₂ ((algebraMap L (AlgebraicClosure L)).comp e.toRingHom) α' f = 0
      rw [← eval₂_map]; exact hα'_zero)
    rw [hqα]
    exact hS (isPolySolvableByRadicals_iff.mp hsolv w (mem_rootSet.mpr ⟨hf0, hw_root⟩))

end Papers.arxiv_2406_14221
